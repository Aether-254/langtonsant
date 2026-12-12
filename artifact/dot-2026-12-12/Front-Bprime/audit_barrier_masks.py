#!/usr/bin/env python3
"""Independently reconstruct the return masks in BP160 and BP161.

Usage: python3 audit_barrier_masks.py
The Lean proof checks closure of the supplied tables directly. Neither this
program nor the assertion that the tables are minimal is in the trust base.
"""

from collections import deque
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent


def scan(side: int, entries: tuple[int, ...]) -> tuple[list[int], int, int]:
    """Start with white. Explore each possible re-entry after a west exit."""
    pending, seen = deque([0]), {0}
    total_steps = longest = 0
    while pending:
        mask = pending.popleft()
        for start in entries:
            bits, x, y, d, steps = mask, 0, start, 1, 0
            while 0 <= x < side and 0 <= y <= side:
                bit = 1 << (16 * x + y)
                # Heading indices N=0, E=1, S=2, W=3. White turns right.
                d = (d + (-1 if bits & bit else 1)) % 4
                bits ^= bit
                x += (0, 1, 0, -1)[d]
                y += (1, 1, -1, -1)[d]
                steps += 1
                if steps >= 104:
                    raise ValueError("excursion exceeded the certificate fuel")
            total_steps += steps
            longest = max(longest, steps)
            if not 0 <= y <= side:
                continue  # first violation of the strip
            if x != -1:
                raise ValueError("east exit inside strip")
            if bits not in seen:
                seen.add(bits)
                pending.append(bits)
    return sorted(seen), longest, total_steps


def lean_masks(side: int, first: int) -> list[int]:
    if side == 6:
        text = (ROOT / "BP160WhiteBarrierSix.lean").read_text(encoding="utf-8")
        content = text.split(f"def masks{first} : List Nat := [", 1)[1].split("]", 1)[0]
    else:
        text = (ROOT / "BP161WhiteBarrierEight.lean").read_text(encoding="utf-8")
        stem = text.split(f"def masks{first}", 1)[1].split(f"def valid{first}", 1)[0]
        content = " ".join(re.findall(r"\.leaf \[([^\]]+)\]", stem))
    return [int(x, 16) for x in re.findall(r"0x[0-9a-f]+", content)]


def main() -> None:
    for side in (6, 8):
        for first in (1, 2):
            entries = tuple(range(first, side + 1, 2))
            masks, longest, total = scan(side, entries)
            if masks != lean_masks(side, first):
                raise ValueError(f"certificate table differs: {side=} {entries=}")
            if longest >= (64 if side == 6 else 104):
                raise ValueError("fuel must also cover the final exit test")
            print(f"span {side}, entries {entries}, {len(masks)} masks, "
                  f"longest {longest}, {total} total internal steps: MATCH")


if __name__ == "__main__":
    main()
