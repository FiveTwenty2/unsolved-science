"""Run the full proof with Python 3, SymPy, and a C++17 g++ compiler.

Run: python3 reproduce.py
Input: all simple graphs from Brendan McKay's collection, orders 2 through 9,
concatenated in that order. https://users.cecs.anu.edu.au/~bdm/data/graphs.html
"""

import gzip
import hashlib
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory


HERE = Path(__file__).resolve().parent
INPUT_SHA256 = "ed6e1c0f4262cc90c2152bb36c02fd8b8ad914bc24800efc2cd2891874a94e5b"


def main():
    data = gzip.decompress((HERE / "graphs.g6.gz").read_bytes())
    if hashlib.sha256(data).hexdigest() != INPUT_SHA256:
        raise ValueError("graph dataset checksum mismatch")

    with TemporaryDirectory() as directory:
        executable = Path(directory) / "screen"
        # A signed integer overflow in the screen aborts verification.
        subprocess.run(["g++", "-std=c++17", "-O3", "-ftrapv", str(HERE / "screen.cpp"),
                        "-o", str(executable)], check=True)
        run = subprocess.run([str(executable)], input=data, capture_output=True, check=True)
        print(run.stderr.decode().strip(), flush=True)
        checked = subprocess.run([sys.executable, str(HERE / "certify.py")],
                                 input=run.stdout, stdout=subprocess.PIPE, check=True)
        print(checked.stdout.decode().strip())
        if run.stderr != (b"graphs=288265 pairs=10258420 identically_tied=322857 "
                          b"unresolved=1754\n"):
            raise ValueError("graph or vertex-pair census differs from the reported census")
        if checked.stdout.splitlines() != [
            b"Ten-vertex witness verified.",
            b"Residual pairs by number of distinct admissible roots: [(0, 1629), (1, 125)]",
        ]:
            raise ValueError("exact root counts differ from the reported counts")
        print("Verified minimum: 10 vertices.")


if __name__ == "__main__":
    main()
