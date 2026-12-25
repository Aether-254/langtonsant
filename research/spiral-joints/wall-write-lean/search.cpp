// All sets of n flips in a window of a wall of the 12-square spiral, by simulation of a strip of 16 blocks.
// usage: search START n PHASE   START: 0 clean wall, 1 double joint JJ, 2 J V J;  PHASE: 0 before an even pass, 1 before an odd one
// Window: rows -6..1 of the pass; columns 3..-(w+3) around the pattern of width w (clean wall: 10 columns, the
// first flip in the first 4).  A run is `lost` if the ant leaves the strip, or if one pass takes more than 4096 steps;
// `unsettled` if the board (rows -8..7) does not repeat after two passes before pass 30.  J / j: joint on even / odd passes.
// Output: words of an even and an odd pass after settling, number of sets, up to 8 examples (column 0 = start of the pattern).
#include <cstdio>
#include <cstring>
#include <vector>
#include <string>
#include <map>
#include <algorithm>
using namespace std;
const int W=16, X0=4*W+20, NX=4*W+40, Y0=20, NY=90;
typedef unsigned char u8;
struct B{u8 c[NY][NX];};
static string wd;
void forced(B&b,int x,int y,int n){int dx=0,dy=1; const char*V="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"; for(int q=0;q<32*n;q++){b.c[y+Y0][x+X0]^=1;int nx,ny;if(V[q%32]=='L'){nx=-dy;ny=dx;}else{nx=dy;ny=-dx;}dx=nx;dy=ny;x+=dx;y+=dy;}}
bool pass0(B&b,int k,bool rec);
bool pass(B&b,int k,bool rec){int s=k%2?2:0; forced(b,12+s,2*k,3); bool r=pass0(b,k,rec); forced(b,-4*W+s,2*k,3); return r;}
bool pass0(B&b,int k,bool rec){ int x=(k%2?2:0),y=2*k,dx=0,dy=1; int tx=-4*W+x; if(rec)wd.clear();
 for(int t=0;t<32*W*8;t++){ if(t&&x==tx&&y==2*k&&dx==0&&dy==1)return true;
  int i=y+Y0,j=x+X0; if(j<1||j>=NX-1||i<1||i>=NY-1||x>4||y>2*k+8||y<2*k-12)return false;
  u8&v=b.c[i][j]; if(rec)wd+=v?'L':'R'; int nx,ny; if(v){nx=-dy;ny=dx;}else{nx=dy;ny=-dx;} dx=nx;dy=ny; v^=1; x+=dx;y+=dy; }
 return false;}
bool eqsh(B&a,B&b,int k){ // window of b before pass k+2 equals window of a before pass k
 for(int r=-8;r<8;r++) if(memcmp(a.c[2*k+r+Y0],b.c[2*k+4+r+Y0],NX))return false; return true;}

string strip(string w){string V="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR"; string J0="RRRLRLRRLLLLRRLLLLRRLRRRRLRLLLLRLRRRRLLLLRLR",J1="RRRLRLLLLRRRRLRRLRRRRLRLLRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRRRRLLLLRLLRRRRLLRLR"; string o; size_t i=0; while(i<w.size()){ if(!w.compare(i,32,V)){o+='V';i+=32;} else if(!w.compare(i,44,J0)){o+='J';i+=44;} else if(!w.compare(i,76,J1)){o+='j';i+=76;} else {o+="?"+w.substr(i,w.size()-i);break;}}
 return o;}
// settled board normalised at k=6 (even). flips given with phase f (0/1), rows relative to 2(6+f)
struct Res{int st;B b;string w0,w1;int set;}; // st 0 lost 1 unsettled 2 ok
void norm(const B&t,int k,B&o){ memset(&o,0,sizeof o); for(int y=-10;y<8;y++)memcpy(o.c[12+y+Y0],t.c[2*k+y+Y0],NX);}
void go(const B&base,int f,const pair<int,int>*c,int n,Res&r){ B b=base; int k=6; if(f){pass(b,6,false);k=7;}
 for(int i=0;i<n;i++)b.c[2*k+c[i].second+Y0][c[i].first+X0]^=1; int k0=k;
 static B h[40]; r.st=1; for(;k<30;k++){ h[k]=b; if(k>=k0+2&&eqsh(h[k-2],b,k-2)){r.st=2;r.set=k-2-k0;break;} if(!pass(b,k,false)){r.st=0;return;} }
 if(r.st!=2)return; if(k%2){pass(b,k,false);k++;} norm(b,k,r.b); B q=b; pass(q,k,true); r.w0=strip(wd); pass(q,k+1,true); r.w1=strip(wd); }
int main(int c,char**v){ int start=atoi(v[1]),n=atoi(v[2]),f=atoi(v[3]); B cl; memset(&cl,0,sizeof cl); for(int k=0;k<6;k++)forced(cl,12+(k%2?2:0),2*k,W+6);
 Res r; pair<int,int> m1[3]={{-33,-4},{-33,-2},{-36,-1}},m2[3]={{-37,-2},{-38,-3},{-41,0}}; go(cl,0,m1,0,r); int w=0; if(start>=1){go(r.b,0,m1,3,r);w=12;} if(start==2){go(r.b,0,m2,3,r);w=16;}
 B cur=r.b; string self=r.w0+" "+r.w1; printf("start %s\n",self.c_str());
 vector<pair<int,int>> cells; for(int x=start?3:0;x>=(start?-w-3:-9);x--)for(int y=-6;y<=1;y++)cells.push_back({x-28,y}); int m=cells.size(); vector<int> id(n); for(int i=0;i<n;i++)id[i]=i;
 pair<int,int> cc[8]; long tot=0; map<string,pair<long,vector<string>>> out;
 while(true){ if(!start&&cells[id[0]].first<=-32)break; for(int i=0;i<n;i++)cc[i]=cells[id[i]]; tot++; go(cur,f,cc,n,r); string key=r.st==0?"lost":r.st==1?"unsettled":r.w0+" "+r.w1; auto&o=out[key]; o.first++;
  if(r.st&&key!=self&&o.second.size()<8){string s;char t[40];for(int i=0;i<n;i++){sprintf(t,"(%d,%d)",cc[i].first+28,cc[i].second);s+=t;}o.second.push_back(s+" settled after "+to_string(r.set));}
  int i=n-1; while(i>=0&&id[i]==m-n+i)i--; if(i<0)break; id[i]++; for(int j=i+1;j<n;j++)id[j]=id[j-1]+1; }
 printf("sets %ld\n",tot); for(auto&p:out){printf("%s : %ld%s\n",p.first.c_str(),p.second.first,p.first==self?" (no change)":"");for(auto&s:p.second.second)printf("    %s\n",s.c_str());} }
