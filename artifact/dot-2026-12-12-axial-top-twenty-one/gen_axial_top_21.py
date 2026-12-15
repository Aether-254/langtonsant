"""Kernel certificates for the upper wall, budget 21."""
from gen_axial_top_stream import Search, emit_piece

if __name__ == '__main__':
    root = Search(False).choose(([], [], []), 2, 21, 1, [])
    start = 'start false root 2 21'
    split, subjob = root, start
    # Follow the branch growing the first row. At that row both
    # tags must be false. Splitting keeps each Lean file smaller.
    for _ in range(3):
        split = split.kids[0].kids[0].kids[1]
        subjob = f'branch true (branch false (branch false ({subjob})))'
    more = split.kids[0].kids[0].kids[1]
    morejob = f'branch true (branch false (branch false ({subjob})))'
    emit_piece(more, 'topTwentyOneFive', morejob, 'AxialRailTopTwentyOneFive.lean',
               'AxialRailStreaming')
    emit_piece(split, 'topTwentyOneFour', subjob, 'AxialRailTopTwentyOneFour.lean',
               'AxialRailTopTwentyOneFive', more, 'topTwentyOneFive')
    emit_piece(root, 'topTwentyOne', start, 'AxialRailTopTwentyOne.lean',
               'AxialRailTopTwentyOneFour', split, 'topTwentyOneFour', 180)
