"""rattle-smith: a random program generator for the Rattle compiler.

Csmith generates C programs that avoid undefined behaviour and checks that
every compiler computes the same checksum. Rattle has no undefined behaviour to
avoid, so rattle-smith generates something stronger: programs that come with a
specification, loop invariants and a proof, and a mutation oracle made of
programs that the compiler is required to reject.
"""

__version__ = "0.1.0"
