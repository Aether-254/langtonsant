// Forward search for corners that are rebuilt lap after lap.
// Two half-infinite walls (types A then B) meet in a convex or concave corner. The corner is filled with random junk.
// Every lap the ant starts in its steady pose on wall A, moved by the known shift of that wall, and must leave steadily
// along wall B. Nothing else is assumed. Starts that survive 48 laps are tested for corner words that repeat after m <= 10
// laps. Start and end of a lap stay D squares away from the corner; beyond them the clean walls are written by `paint`.
// usage: grow A B convex|concave seconds seed [replay "x,y x,y ..." offA offB]
// The environment variable EXTRA (default 2000) is the number of turns that a lap may need more than a straight one.
use std::{collections::HashMap,env,time::Instant};
#[derive(Clone)] pub struct W{name:&'static str,west:bool,p:i32,l:i32,rows:Vec<Vec<bool>>,word:Vec<bool>,pose:(i32,i32,i32),s:i32,r:i32,patch:Option<(i32,i32)>}
fn rows(s:&str)->Vec<Vec<bool>>{s.split(' ').map(|r|r.bytes().map(|b|b==b'X').collect()).collect()}
fn w(name:&'static str,west:bool,l:i32,rs:&str,word:&str,pose:(i32,i32,i32),s:i32,r:i32,patch:Option<(i32,i32)>)->W{let rows=rows(rs);W{name,west,p:rows[0].len() as i32,l,rows,word:word.bytes().map(|b|b==b'L').collect(),pose,s,r,patch}}
fn walls()->Vec<W>{vec![
 w("V",true,4,"XX.. XXXX XX..","LLLLRLRRRRLLLLRLRRRRLRLLLLRRRRLR",(0,-1,3),2,2,None),
 w("24",true,4,"XX.. .... ..XX","LRRLRRRRLRRRRLLLLRLLLLRL",(1,0,3),1,1,None),
 w("48",true,4,"XX.. ..XX X..X XX.. XX.. X..X .XX. ..XX ..XX .XX. X..X XX.. XX.. X..X .XX. ..XX ..XX .XX. X..X XX.. XX.. X..X .XX. ..XX ..XX .XX. X..X XX..","RRRRLRRLRRLRRLLRRRRLLRRLLLLRRLLRLRRRRLRRRRLLLLRL",(1,1,2),2,4,None),
 w("line",true,2,"X","RLRRRRLRRRRLLLLRLLLL",(0,1,3),1,3,Some((0,1))),
 w("three",true,2,"X X X","LLLLRLLLLRRRRLRRRRLR",(0,-1,3),1,1,Some((1,1))),
 w("right",false,2,"X","LLRR",(0,0,2),1,1,None)]}
const DX:[i32;4]=[0,1,0,-1]; const DY:[i32;4]=[1,0,-1,0];
const H:i32=400; const D:i32=48; const S:usize=2*H as usize;
#[derive(Clone,Copy)] struct Fr{tx:i32,ty:i32,nx:i32,ny:i32,th:i32}
impl Fr{fn u(&self,x:i32,y:i32)->i32{x*self.tx+y*self.ty} fn v(&self,x:i32,y:i32)->i32{x*self.nx+y*self.ny}}
fn frames(west:bool,convex:bool)->(Fr,Fr){let f=|th:i32,nh:i32|Fr{tx:DX[th as usize],ty:DY[th as usize],nx:DX[nh as usize],ny:DY[nh as usize],th};
 match(west,convex){(true,true)=>(f(3,0),f(2,3)),(true,false)=>(f(3,0),f(0,1)),(false,true)=>(f(1,0),f(2,1)),(false,false)=>(f(1,0),f(0,3))}}
struct Rng(u64); impl Rng{fn n(&mut self)->u64{self.0^=self.0<<13;self.0^=self.0>>7;self.0^=self.0<<17;self.0.wrapping_mul(0x2545F4914F6CDD1D)>>16} fn b(&mut self,k:i32)->i32{(self.n()%k as u64) as i32}}
struct Sim{a:W,b:W,fa:Fr,fb:Fr,convex:bool,oa:i32,ob:i32,g:Vec<u8>,log:Vec<u32>,wd:Vec<bool>,extra:usize}
fn at(x:i32,y:i32)->usize{((y+H) as usize)*S+(x+H) as usize}
fn col(w:&W,u:i32,dep:i32,off:i32)->bool{dep>=0&&(dep as usize)<w.rows.len()&&w.rows[dep as usize][(if w.west{-(u-off)}else{u-off}).rem_euclid(w.p) as usize]}
impl Sim{
 fn base(&self,x:i32,y:i32)->bool{let(d1,d2)=(-self.fa.v(x,y),-self.fb.v(x,y)); let one=if self.convex{if d1<0||d2<0{return false} d1<=d2}else{if d1<0&&d2<0{return false} if d2<0{true}else if d1<0{false}else{d1<=d2}};
  if one{col(&self.a,self.fa.u(x,y),d1,self.oa)}else{col(&self.b,self.fb.u(x,y),d2,self.ob)}}
 fn fill(&mut self){for y in -H..H{for x in -H..H{let b=self.base(x,y);self.g[at(x,y)]=if x.abs()>H-6||y.abs()>H-6{2}else{b as u8}}}}
 fn pose(w:&W,off:i32,n:i32)->(i32,i32,i32){let u=(if w.west{-w.pose.0}else{w.pose.0})+off+w.s*n;(u,w.pose.1+w.r*n,w.pose.2-if w.west{3}else{1})}
 // write the clean wall with its top row at `top` between the columns u0 and u1
 fn paint(&mut self,isb:bool,top:i32,off:i32,u0:i32,u1:i32){ let(w,f)=if isb{(&self.b,self.fb)}else{(&self.a,self.fa)}; let mut t=vec![]; for v in top-w.rows.len() as i32-w.r..=top+4{for u in u0..=u1{ let i=at(u*f.tx+v*f.nx,u*f.ty+v*f.ny); if self.g[i]<2&&(self.g[i]!=0)!=col(w,u,top-v,off){t.push(i as u32)}}} for i in t{self.g[i as usize]^=1;self.log.push(i)} }
 // laps survived; rec = turns of every lap with the start position, and the phase of wall B
 fn run(&mut self,laps:i32,junk:&[(i32,i32)],mut rec:Option<&mut Vec<(Vec<bool>,i32,i32)>>)->i32{ self.log.clear();
  for &(x,y) in junk{let i=at(x,y);self.g[i]^=1;self.log.push(i as u32)}
  let sg=if self.convex{1}else{-1}; let(ra,rb)=(self.a.r*sg,self.b.r*sg); let mut done=0; let mut wd=std::mem::take(&mut self.wd); let tb=self.b.word.len(); let vt=16/self.b.l as usize*tb;
  let cap=((4*D)*(self.a.word.len() as i32/self.a.l).max(self.b.word.len() as i32/self.b.l)) as usize+self.extra; let mut cand:Vec<usize>=vec![]; let mut us:Vec<(i32,i32)>=vec![];
  'l:for n in 0..laps{ let(u0,v0,dh)=Self::pose(&self.a,self.oa,n); let pl=self.a.p.max(self.a.l); let lo=-D+rb*n; let u=lo+(u0-lo).rem_euclid(pl);
   let(mut x,mut y)=(u*self.fa.tx+v0*self.fa.nx,u*self.fa.ty+v0*self.fa.ny); let mut h=(self.fa.th+dh).rem_euclid(4); let(sx,sy)=(x,y);
   if let Some((dx,dy))=self.a.patch{let du=if self.a.west{-dx}else{dx};let i=at(x+du*self.fa.tx+dy*self.fa.nx,y+du*self.fa.ty+dy*self.fa.ny);self.g[i]^=1;self.log.push(i as u32)}
   let(bu,bv,bh)=Self::pose(&self.b,0,0); let bh=(self.fb.th+bh).rem_euclid(4); let ex=D-ra*n; wd.clear(); cand.clear(); us.clear();
let mut i=at(x,y); let mut ub=self.fb.u(x,y); let di=[S as isize,1,-(S as isize),-1]; let du=[self.fb.u(0,1),self.fb.u(1,0),self.fb.u(0,-1),self.fb.u(-1,0)]; let mut hh=h as usize;
   while ub<ex{ let g=self.g[i]; if g>1||wd.len()>cap{break 'l} self.g[i]=g^1; self.log.push(i as u32); wd.push(g==1); hh=(hh+1+2*g as usize)&3; i=(i as isize+di[hh]) as usize; ub+=du[hh]; }
   x=(i%S) as i32-H; y=(i/S) as i32-H; h=hh as i32; let hit=wd.len(); let mut z=0; // now wait for steady turns along wall B; a joint may lie across the exit line
   let k=loop{ if z<cand.len()&&wd.len()==cand[z]+vt{ if (cand[z]..wd.len()).all(|i|wd[i]==self.b.word[(i-cand[z])%tb]){break z} z+=1; continue}
    let ub=self.fb.u(x,y); if ub>ex+56||wd.len()>hit+16*tb{break 'l} let dv=self.fb.v(x,y)-bv; if h==bh{cand.push(wd.len());us.push((ub,dv))}
    let i=at(x,y); if self.g[i]>1{break 'l} let l=self.g[i]!=0; self.g[i]^=1; self.log.push(i as u32); wd.push(l); h=(h+if l{3}else{1})&3; x+=DX[h as usize]; y+=DY[h as usize]; };
   let(uu,dv)=us[k]; let from=uu+6;
   self.paint(false,self.a.r*(n+1),self.oa+self.a.s*(n+1),lo+rb.min(0)-24,lo+12); self.paint(true,dv+self.b.r,uu-bu+self.b.s,from,ex+90);
   done+=1; if let Some(r)=rec.as_mut(){r.push((wd.clone(),sx,sy))} }
  while let Some(i)=self.log.pop(){self.g[i as usize]^=1} self.wd=wd; done }
 // core of a lap: the turns between steady wall A and steady wall B, and where it begins
 fn core(&self,(w,sx,sy):&(Vec<bool>,i32,i32))->(String,i32,i32){ let(ta,tb)=(self.a.word.len(),self.b.word.len()); let mut p=0; while p<w.len()&&w[p]==self.a.word[p%ta]{p+=1} let mut q=0; while q<w.len()-p&&w[w.len()-1-q]==self.b.word[tb-1-q%tb]{q+=1}
  let(u0,_,dh)=Self::pose(&self.a,0,0);let _=u0; let(mut x,mut y,mut h)=(*sx,*sy,(self.fa.th+dh).rem_euclid(4)); for i in 0..p{h=(h+if w[i]{3}else{1})&3;x+=DX[h as usize];y+=DY[h as usize]}
  (w[p..w.len()-q].iter().map(|b|if *b{'L'}else{'R'}).collect(),x,y) }
}
fn main(){ let a:Vec<String>=env::args().collect(); let ws=walls(); let f=|n:&str|ws.iter().find(|w|w.name==n).unwrap().clone(); let(wa,wb)=(f(&a[1]),f(&a[2])); assert!(wa.west==wb.west); let convex=a[3]=="convex"; let secs:f64=a[4].parse().unwrap(); let seed:u64=a[5].parse().unwrap();
 let(fa,fb)=frames(wa.west,convex); let(pa,pb)=(wa.p.max(wa.l),wb.p.max(wb.l)); let mut s=Sim{a:wa,b:wb,fa,fb,convex,oa:0,ob:0,g:vec![0;S*S],log:vec![],wd:vec![],extra:env::var("EXTRA").map_or(2000,|x|x.parse().unwrap())};
 let big=48; let mut rng=Rng(seed.wrapping_mul(0x9E3779B97F4A7C15)|1); let t0=Instant::now(); let mut tr=0u64; let mut sur=[0u64;4]; let mut unres=0; let mut hist=[0u64;49]; let mut found:HashMap<String,(u64,usize)>=HashMap::new();
 let mut each=|s:&mut Sim,junk:&Vec<(i32,i32)>,tr:u64,sur:&mut [u64;4]|{ let k=s.run(3,junk,None); sur[k as usize]+=1; if k<3{return} let mut r=vec![]; let k=s.run(12,junk,None); if k<12{hist[k as usize]+=1;return} let k=s.run(big,junk,Some(&mut r)); hist[k as usize]+=1; if k<big{return}
  let c:Vec<_>=r.iter().map(|z|s.core(z)).collect(); let n=c.len(); let sg=(s.a.r*s.fa.nx+s.b.r*s.fb.nx,s.a.r*s.fa.ny+s.b.r*s.fb.ny);
  let m=(1..=10i32).find(|&m|(n-2*m as usize..n).all(|i|{let j=i-m as usize;c[i].0==c[j].0&&(c[i].1-c[j].1,c[i].2-c[j].2)==(m*sg.0,m*sg.1)}));
  match m{None=>{unres+=1; if unres<=30{println!("UNRESOLVED off={},{} cores={:?} junk={}",s.oa,s.ob,c[n-6..].iter().map(|z|z.0.len()).collect::<Vec<_>>(),junk.iter().map(|z|format!("{},{}",z.0,z.1)).collect::<Vec<_>>().join(" "))}},
   Some(m)=>{let m=m as usize; let v:Vec<_>=c[n-m..].iter().map(|z|z.0.clone()).collect(); let key=(0..m).map(|i|{let mut z=v[i..].to_vec();z.extend(v[..i].to_vec());z.join("|")}).min().unwrap(); let e=found.entry(key.clone()).or_insert((0,m)); e.0+=1; if e.0==1{println!("CORNER m={} steps={:?} trial={} off={},{} junk={}\n   {}",m,v.iter().map(|z|z.len()).collect::<Vec<_>>(),tr,s.oa,s.ob,junk.iter().map(|z|format!("{},{}",z.0,z.1)).collect::<Vec<_>>().join(" "),key)}}} };
 if a.len()>6{ s.oa=a[8].parse().unwrap(); s.ob=a[9].parse().unwrap(); s.fill(); let j:Vec<(i32,i32)>=a[7].split(' ').filter(|z|!z.is_empty()).map(|z|{let q=z.split_once(',').unwrap();(q.0.parse().unwrap(),q.1.parse().unwrap())}).collect(); each(&mut s,&j,0,&mut sur); println!("{:?}",sur); return }
 let per=secs/((pa*pb) as f64); let mut skipped=0; let mut c=0;
 for oa in 0..pa{for ob in 0..pb{ c+=1; s.oa=oa;s.ob=ob; // parity of x+y+heading must agree
  let par=|w:&W,f:&Fr,o:i32|{let(u,v,dh)=Sim::pose(w,o,0);(u*(f.tx+f.ty)+v*(f.nx+f.ny)+f.th+dh).rem_euclid(2)}; if par(&s.a,&s.fa,oa)!=par(&s.b,&s.fb,ob){skipped+=1;continue}
  s.fill(); while t0.elapsed().as_secs_f64()<per*c as f64{ for _ in 0..200{ tr+=1; let bw=2+rng.b(11); let bh=2+rng.b(11); let cx=rng.b(13)-6-bw/2; let cy=rng.b(13)-6-bh/2; let dn=[10,20,35,50][rng.b(4) as usize]; let mut j=vec![]; for x in cx..cx+bw{for y in cy..cy+bh{if rng.b(100)<dn{j.push((x,y))}}} each(&mut s,&j,tr,&mut sur);} } }}
 let mut z:Vec<_>=found.iter().collect(); z.sort_by_key(|q|std::cmp::Reverse(q.1.0)); println!("SUMMARY {} {} {} trials={} after0/1/2/3laps={:?} longer={:?} parity-skipped offsets={} corners={} unresolved={} hits={:?}",s.a.name,s.b.name,a[3],tr,sur,&hist[3..],skipped,z.len(),unres,z.iter().take(12).map(|q|(q.1.1,q.0.len(),q.1.0)).collect::<Vec<_>>()); }
