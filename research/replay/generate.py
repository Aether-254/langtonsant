"""Untrusted data production. Invoke through run.py, not in a checkout."""
import hashlib
from pathlib import Path
import resource
import shutil
import subprocess
import sys

ENERGY = "a4d5aa06869d9712e82ca65f867038535afcbfbce350ba96472e8528b5919ed4"
TWELVE = "3634e49c24b9979934a2197293f185afc42c5b0e2e16e9f00e5d5785b4c1292a"
MIRROR = "661248f9bc354a80fe08bee9b89034ca5b28fe09a87bb9736758a4442caa4941"
ROSTER = "c14908c377b72432d1fd6cb65e854fa5070186ad2d9f62c353ac2bdbc67e7415"
SEXTANT = "60ac0e32db55ff99901501f09512532f8f7081b3e5164d1ea92133a4adb13478"
RAMP = {
    "west": (0, 4, 10, 250000, "28ca9042e668e7c60f51cb771e7fc4339d321a6b4f0ea2535a0b4732d30d469c"),
    "south": (1, 4, 10, 150000, "0e7942de8453cd782523574be48812e195a11ae1f230aa657c7dbedcef4386ea"),
    "east": (0, 5, 9, 150000, "e8a0686242634d50173a72891225251dc8fdd70e194cc789cc8a89a77d915fb1"),
}


def run(*args):
    print(" ".join(map(str, args)), flush=True)
    subprocess.run(list(map(str, args)), check=True)


def python(script, *args):
    run(sys.executable, "-I", script, *args)


def upstream(name):
    return Path("/src/upstream/dot-2026-12-12-" + name)


def check(name, digest):
    with open(name, "rb") as f:
        actual = hashlib.file_digest(f, "sha256").hexdigest()
    if actual != digest:
        raise ValueError(f"{name}: expected {digest}, got {actual}")
    print("SHA256", actual, name, flush=True)


def original():
    chain = ("LangtonsAnt TenMask TenFrontier TenClosure TenPair TenBits TenBuckets "
             "TenRoster TenRosterSearch").split()
    for m in chain:
        shutil.copy("/src/" + m + ".lean", ".")
        run("lean", "-j1", "-M1536", "-DwarningAsError=true", "-c", m + ".c",
            "-o", m + ".olean", m + ".lean")
        run("leanc", "-O3", "-c", m + ".c", "-o", m + ".o")
    run("leanc", "-O3", *(m + ".o" for m in chain), "-o", "run")
    run("./run", "rows.tsv")
    check("rows.tsv", ROSTER)
    python(upstream("dictionary") / "make_roster_dict.py", "rows.tsv", "gen-roster")
    for kind, packet, data, digest in [
        ("twelve", "certified-width-twelve", "vector12.bin", TWELVE),
        ("mirror", "mirror", "mirror.tsv", MIRROR),
        ("energy", "energy-window", "energy.bin", ENERGY),
    ]:
        root = upstream(packet)
        cpp = "mirror_rows.cpp" if kind == "mirror" else f"make_{kind}_rows.cpp"
        py = "make_mirror_dict.py" if kind == "mirror" else f"make_{kind}.py"
        run("g++", "-O3", "-std=c++17", root / cpp, "-o", "make-" + kind)
        run("./make-" + kind, data)
        check(data, digest)
        python(root / py, data, "gen-" + kind)
    for kind, packet in [("caps", "footprint"), ("wall", "wall-endpoint"), ("record", "record")]:
        python(upstream(packet) / f"make_{kind}.py", "gen-" + kind)


def ramps(profile):
    run("g++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror",
        "/research/ramp_rows.cpp", "-o", "ramp_rows")
    args = []
    for name, (o, lip, reach, limit, digest) in RAMP.items():
        if name == "east" and profile != "all":
            continue
        if name == "west" and profile in ("uniform", "vent"):
            continue
        table = f"ramp-{name}.tsv"
        run("./ramp_rows", o, lip, reach, limit, table)
        check(table, digest)
        args.extend(["--" + name, table])
    python("/research/make_ramp.py", "gen-ramp", *args)


if __name__ == "__main__":
    profile = sys.argv[1]
    resource.setrlimit(resource.RLIMIT_STACK, (64 << 20, resource.getrlimit(resource.RLIMIT_STACK)[1]))
    shutil.copyfile(upstream("tilt") / "tilt_mask.py", "tilt_mask.py")
    python("tilt_mask.py")
    if profile in ("theory", "edge", "uniform", "vent", "summit", "all"):
        python("/driver/sill.py")
    if profile in ("roof", "edge", "uniform", "all"):
        python("/driver/roof.py", "gen-roof")
    if profile in ("sextant", "all"):
        run("g++", "-O3", "-std=c++17", "-Wall", "-Wextra", "-Werror",
            "/research/sextant_rows.cpp", "-o", "sextant_rows")
        run("./sextant_rows", "sextant-table.bin")
        check("sextant-table.bin", SEXTANT)
        python("/driver/sextant.py", "sextant-table.bin", "gen-sextant")
    if profile in ("edge", "uniform", "vent", "summit", "all"):
        sides = ["Arc"]
        if profile in ("summit", "all"):
            sides.append("Cove")
        if profile in ("uniform", "vent", "all"):
            sides.append("Vent")
        python("/research/make_arc.py", upstream("energy-window"), "gen-arc", "--only", *sides)
    if profile in ("crown", "all"):
        original()
    if profile in ("uniform", "vent", "ridge", "all"):
        ramps(profile)
    if profile in ("ridge", "all"):
        python("/research/make_brink.py", upstream("energy-window"), "gen-brink")
    if profile == "all":
        python("/research/make_brink.py", upstream("energy-window"), "gen-ledge", "--ledge")
        python("/research/make_fascia.py", "gen-fascia-both")
