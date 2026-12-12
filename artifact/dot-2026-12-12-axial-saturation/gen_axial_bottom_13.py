"""Exclude the remaining bottom budget 13 in a saturated height-nine frame."""
from gen_axial_top_stream import Search, emit_piece

if __name__=='__main__':
    root=Search(True).choose(([],[],[]),4,13,1,[])
    emit_piece(root,'bottomThirteen','start true root 4 13',
               'AxialRailBottomThirteen.lean','AxialRailStreaming',chunk=165)
