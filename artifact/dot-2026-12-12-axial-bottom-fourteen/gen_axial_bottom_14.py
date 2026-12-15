"""Exclude the remaining bottom budget 14."""
from gen_axial_top_stream import Search, emit_piece

if __name__=='__main__':
    root=Search(True).choose(([],[],[]),4,14,1,[])
    emit_piece(root,'bottomFourteen','start true root 4 14',
               'AxialRailBottomFourteen.lean','AxialRailStreaming',chunk=165)
