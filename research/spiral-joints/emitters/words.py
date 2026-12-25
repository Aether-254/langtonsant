"""Cuts the words in logs of emit.rs further, at single V, and gives every part its displacement (ant going west).
python3 words.py LOG...      e.g. 267/275 turns is the moving joint 134/62 two or one V before the known corner 69/181"""
import sys, re
from check import V, along
def cut(w):
    out = []
    for i, z in enumerate(w.split(V)):
        if i: out.append("V")
        if z: out.append(f"{len(z)}{along(z)}")
    return " ".join(out)
def main():
  seen = set()
  for f in sys.argv[1:]:
      L = open(f).read().split("\n")
      for i, l in enumerate(L):
          if l.startswith("NEW") and L[i + 1] not in seen:
              seen.add(L[i + 1]); print(l.split()[1], re.search(r"lens=(\[.*?\])", l).group(1), "|", " || ".join(cut(w) for w in L[i + 1].strip().split("|")))
if __name__ == "__main__": main()
