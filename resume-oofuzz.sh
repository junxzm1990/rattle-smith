#!/bin/bash
# Everything that has to happen on oofuzz once it is reachable again, in order.
#
# The host went off the network mid-campaign (see calibration.md, section S),
# so nothing here has been checked against the Rattle compiler since campaign
# 7. Two things are owed before another campaign is worth starting: confirm
# the disk did not refill, and settle which u64 operations actually exist.
set -u
HOST=${1:-oofuzz}
RS=/home/jun/code/rattle-smith
RATTLE=/home/jun/code/rattle/rattle

say() { printf '\n=== %s ===\n' "$1"; }

say "is it up"
ssh -o BatchMode=yes -o ConnectTimeout=20 "$HOST" 'uptime; df -h /home | tail -1' || {
    echo "still unreachable"; exit 1; }

say "what campaign 8 managed before the host went away"
ssh -o BatchMode=yes "$HOST" '
  ls /home/jun/.cache/rattle-smith/hunt8/findings 2>/dev/null | sed "s/:.*//" | sort | uniq -c
  tr -s " " < /home/jun/hunt8.log 2>/dev/null | grep -aE "seeds in|^ [A-Z_]+ [0-9]+$" | tail -6
  echo "seed dirs left behind: $(find /home/jun/.cache/rattle-smith/hunt8 -type d -name "seed-*" 2>/dev/null | wc -l)"'

say "sync the generator"
rsync -az --exclude __pycache__ ./rattlesmith/ "$HOST:$RS/rattlesmith/"
scp -q resume-oofuzz.sh "$HOST:/home/jun/resume-oofuzz.sh"

say "which u64 operations exist (one probe per operator)"
ssh -o BatchMode=yes "$HOST" "export PATH=\$HOME/.local/bin:\$PATH; cd $RS &&
  python3 -u -m rattlesmith.cli probe --rattle-root $RATTLE \
    --work /home/jun/.cache/rattle-smith/probes 2>&1 | grep -iE 'u64_|HOLDS|REFUTED|verdict'"

say "the judges still have teeth"
ssh -o BatchMode=yes "$HOST" "export PATH=\$HOME/.local/bin:\$PATH; cd $RS &&
  python3 -u -m rattlesmith.cli negcontrol --seed 42 --rattle-root $RATTLE \
    --work /home/jun/.cache/rattle-smith/neg 2>&1 | tail -3"

say "campaign 9"
echo "not launched automatically -- read the probe verdicts first, then:"
echo "  ssh $HOST '/home/jun/campaign.sh /home/jun/hunt9.log fuzz \\"
echo "    --count 25000 --start 11000000 --jobs 10 --rattle-root $RATTLE \\"
echo "    --schemas wide,floats,pure,fold,filter,mutate,count,signed,relate \\"
echo "    --swarm --o3-diff --mutate 2 --engine bazel \\"
echo "    --work /home/jun/.cache/rattle-smith/hunt9'"
echo
echo "add --wide-guessed only for the u64 operators whose probe said HOLDS."
