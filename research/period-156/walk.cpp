// walk a b P : all consistent cyclic words of length P with drift (a,-b) on any periodic background, by a plain
// time-ordered search: simulate the ant, branch only on the colour of a cell not yet seen in this period, start in a visit of the
// lowest level across v (so the path never goes below level 0), check the finished word from the definition.
#include <cstdio>
#include <cstdlib>
#include <string>
#include <set>
#include <vector>
#include <algorithm>
using namespace std; int a,b,P; static signed char col[400][400]; char w[200]; int X[200],Y[200]; set<string> S; long nodes=0;
const int DX[4]={1,0,-1,0},DY[4]={0,-1,0,1}; int h0; // E S W N: +1 = right turn
void done(){ for(int i=0;i<P;i++){long bt=1L<<40;int bc=0;for(int j=0;j<P;j++){int ex=X[i]-X[j],ey=Y[i]-Y[j];if(ex%a||ex/a*-b!=ey)continue;long t=j+(long)(ex/a)*P;if(t>i&&t<bt)bt=t,bc=w[j];}
    if(bt<(1L<<40)&&bc==w[i])return;}
  string s(w,w+P),d=s+s,m=s;for(int i=1;i<P;i++)m=min(m,d.substr(i,P));S.insert(m);}
void rec(int t,int x,int y,int h){ nodes++; if(t==P){if(h==h0&&x==a&&y==-b)done();return;}
  if(b*x+a*y<0||abs(x-a)+abs(y+b)>P-t)return; X[t]=x;Y[t]=y;signed char&c=col[x+200][y+200],o=c;
  for(int k=0;k<2;k++){if(o&&o-1!=k)continue; w[t]=k?'L':'R';c=2-k;int g=(h+(k?3:1))&3;rec(t+1,x+DX[g],y+DY[g],g);} c=o;}
int main(int n,char**v){a=atoi(v[1]);b=atoi(v[2]);P=atoi(v[3]);for(h0=0;h0<4;h0++)rec(0,0,0,h0);
  for(auto&s:S)printf("WORD %s\n",s.c_str());printf("COMPLETE walk nodes %ld words %zu\n",nodes,S.size());}
