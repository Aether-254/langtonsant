use std::{collections::{HashMap,BTreeMap},sync::{Mutex,atomic::{AtomicUsize,Ordering::*}},env,fs};
const S:usize=2048; const O:usize=S/2*S+S/2;
const D:[isize;4]=[S as isize,1,-(S as isize),-1];
const VS:&str="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR";
#[derive(Clone)] struct St{g:Vec<u8>,p:usize,h:usize}
impl St{ #[inline] fn go(&mut self,n:usize,out:&mut Vec<u8>){ for _ in 0..n{ let c=self.g[self.p]; out.push(c); self.g[self.p]=c^1; self.h=if c==1{(self.h+3)&3}else{(self.h+1)&3}; self.p=(self.p as isize+D[self.h]) as usize; } } }
type Tok=(usize,Vec<u8>,usize); // number of V, the fixed word after it, start
fn tokens(w:&[u8],v:&[u8])->Vec<Tok>{ let v3=[v,v,v].concat(); let mut r=vec![]; let mut i=0;
  while i+96<=w.len(){ if w[i]==v3[0]&&w[i..i+96]==v3[..]{ let mut j=i; while j+32<=w.len()&&&w[j..j+32]==v{j+=32} r.push((i,j)); i=j }else{i+=1} }
  (0..r.len().saturating_sub(1)).map(|k|((r[k].1-r[k].0)/32,w[r[k].1..r[k+1].0].to_vec(),r[k].0)).collect() }
#[derive(Clone,PartialEq,Eq,Hash,PartialOrd,Ord,Debug)] enum Res{Highway,Edge,Spiral(usize,Vec<(isize,Vec<u8>)>),Other}
fn canon(mut x:Vec<(isize,Vec<u8>)>)->Vec<(isize,Vec<u8>)>{ let mut b=x.clone(); for _ in 0..x.len(){x.rotate_left(1); if x<b{b=x.clone()}} b }
fn classify(w:&[u8],v:&[u8])->(Res,usize){ let mut t=tokens(w,v); t.pop(); let n=t.len();
  for p in 1..=80{ if n<3*p{break}
    let ok=|i:usize|t[i].1==t[i+p].1&&t[i+p].1==t[i+2*p].1&&t[i+2*p].0+t[i].0==2*t[i+p].0;
    if (n-3*p..n-2*p).all(|i|ok(i)){ let mut s=n-3*p; while s>0&&ok(s-1){s-=1}
      let k:Vec<_>=(n-p..n).map(|i|(t[i].0 as isize-t[i-p].0 as isize,t[i].1.clone())).collect();
      if k.iter().all(|x|x.0>=0)&&k.iter().any(|x|x.0>0){return (Res::Spiral(p,canon(k)),t[s].2)} } }
  (Res::Other,w.len()) }
fn trial(base:&St,q:&[usize],g:&mut St,v:&[u8],max:usize)->(Res,usize){ g.g.copy_from_slice(&base.g); g.p=base.p; g.h=base.h; for &c in q{g.g[c]^=1}
  let mut w=Vec::with_capacity(max); while w.len()<max{ g.go(10000,&mut w); let n=w.len(); if n>=5200&&w[n-5200..n-104]==w[n-5096..]{return(Res::Highway,n)}
    let(x,y)=(g.p%S,g.p/S); if x<90||x>S-90||y<90||y>S-90{return(Res::Edge,n)} } classify(&w,v) }
fn main(){ let a:Vec<String>=env::args().collect(); let id=&a[1]; let warm:usize=a[2].parse().unwrap(); let kmax:usize=a[3].parse().unwrap(); let max:usize=a[4].parse().unwrap(); let cap:usize=a[5].parse().unwrap();
  let v:Vec<u8>=VS.bytes().map(|c|(c==b'L') as u8).collect();
  let f=fs::read_to_string("seeds.txt").unwrap(); let l:Vec<&str>=f.lines().find(|l|l.split(' ').next()==Some(id)).unwrap().split(' ').collect();
  let at=|x:isize,y:isize|(O as isize+y*S as isize+x) as usize;
  let mut b=St{g:vec![0;S*S],p:at(l[1].parse().unwrap(),l[2].parse().unwrap()),h:l[3].parse().unwrap()};
  for c in &l[4..]{let(x,y)=c.split_once(',').unwrap(); b.g[at(x.parse().unwrap(),y.parse().unwrap())]=1}
  let mut w=vec![]; b.go(warm,&mut w);
  let mut g=b.clone(); let(r0,s0)=trial(&b,&[],&mut g,&v,max);
  let Res::Spiral(p0,ref base)=r0 else{panic!("base {:?}",r0)};
  let nm=|w:&Vec<u8>|w.iter().map(|&c|if c==1{'L'}else{'R'}).collect::<String>();
  println!("== {} base p={} settle={} k={:?} wordlens={:?}",id,p0,s0,base.iter().map(|x|x.0).collect::<Vec<_>>(),base.iter().map(|x|x.1.len()).collect::<Vec<_>>());
  // cells read during the next double lap in a 12-square window at the middle of each long V run
  let mut t=b.clone(); let mut w=vec![]; let mut path=vec![]; for _ in 0..60000{path.push(t.p); t.go(1,&mut w)}
  let tk=tokens(&w,&v); let mut wins:Vec<Vec<usize>>=vec![]; 
  for (n,_,s) in tk.iter().take(p0){ if *n<1{continue} let c=s+32*n; let mut cells:Vec<usize>=path[c.saturating_sub(32)..c+WL(&tk,*s)+32].to_vec(); cells.sort(); cells.dedup(); wins.push(cells) }
  let mut jobs:Vec<Vec<usize>>=vec![]; for cs in &wins{ for i in 0..cs.len(){jobs.push(vec![cs[i]]); if kmax>1{for j in i+1..cs.len(){jobs.push(vec![cs[i],cs[j]]); if kmax>2{for k in j+1..cs.len(){jobs.push(vec![cs[i],cs[j],cs[k]])}}}}} }
  jobs.sort(); jobs.dedup(); let tot=jobs.len();
  // above the cap, sample with a fixed stride
  if tot>cap{ let mut x=88172645463325252u64; for i in 0..cap{ x^=x<<13;x^=x>>7;x^=x<<17; let j=i+(x as usize)%(tot-i); jobs.swap(i,j)} jobs.truncate(cap) }
  println!("windows={} cells={:?} candidates={} tested={}",wins.len(),wins.iter().map(|x|x.len()).collect::<Vec<_>>(),tot,jobs.len());
  let nx=AtomicUsize::new(0); let out:Mutex<Vec<(Vec<usize>,Res,usize)>>=Mutex::new(vec![]);
  std::thread::scope(|sc|for _ in 0..6{sc.spawn(||{let mut g=b.clone(); loop{let i=nx.fetch_add(1,Relaxed); if i>=jobs.len(){break} let(r,s)=trial(&b,&jobs[i],&mut g,&v,max); out.lock().unwrap().push((jobs[i].clone(),r,s))}});});
  let out=out.into_inner().unwrap(); let mut c:BTreeMap<String,usize>=BTreeMap::new(); let mut kinds:HashMap<Res,(usize,Vec<usize>,usize)>=HashMap::new(); let mut hw=(0,vec![]);
  for (q,r,s) in &out{ let n=match r{Res::Highway=>{if *s>hw.0{hw=(*s,q.clone())}"highway"},Res::Edge=>"edge",Res::Other=>"other",x if *x==r0=>"same spiral",_=>"new spiral"}; *c.entry(n.into()).or_default()+=1;
    if n=="other"||n=="edge"{println!("{} {:?}",n,q.iter().map(|c|((c%S) as isize-1024,(c/S) as isize-1024)).collect::<Vec<_>>())}
    if matches!(r,Res::Spiral(..)){let e=kinds.entry(r.clone()).or_insert((0,q.clone(),0)); e.0+=1; if *s>e.2{e.2=*s; e.1=q.clone()}} }
  println!("{:?}",c); println!("longest before highway: {} {:?}",hw.0,hw.1.iter().map(|c|((c%S) as isize-1024,(c/S) as isize-1024)).collect::<Vec<_>>());
  let mut ks:Vec<_>=kinds.iter().collect(); ks.sort_by_key(|x|std::cmp::Reverse(x.1.0));
  println!("distinct spirals={}",ks.len());
  for (r,(n,q,s)) in ks.iter().take(40){ if let Res::Spiral(p,k)=r{ println!("n={} p={} settle={} k={:?} lens={:?} ex={:?}",n,p,s,k.iter().map(|x|x.0).collect::<Vec<_>>(),k.iter().map(|x|x.1.len()).collect::<Vec<_>>(),q.iter().map(|c|((c%S) as isize-1024,(c/S) as isize-1024)).collect::<Vec<_>>());
     for x in k{ if !base.iter().any(|b|b.1==x.1){println!("    new word {} {}",x.1.len(),nm(&x.1))} } } }
}
#[allow(non_snake_case)] fn WL(t:&[Tok],s:usize)->usize{t.iter().find(|x|x.2==s).unwrap().1.len()}
