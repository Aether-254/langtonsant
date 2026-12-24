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

  let bits:usize=kmax; // kmax = number of bits; cap = largest slot spacing, in units of 4 squares
  let mut t=b.clone(); let mut w=vec![]; let mut path=vec![]; for _ in 0..120000{path.push(t.p); t.go(1,&mut w)}
  let tk=tokens(&w,&v); let clean=(0..p0).filter(|&i|tk[i].0>=bits*cap+20).collect::<Vec<_>>();
  println!("runs V counts={:?}",tk.iter().take(p0).map(|x|x.0).collect::<Vec<_>>());
  for &r in &clean{ let(n,_,st)=tk[r].clone(); let c0=st+32*((n-bits*cap)/2); let dv=path[c0+32] as isize-path[c0] as isize;
    let mut cells:Vec<usize>=path[c0-32..c0+64].to_vec(); cells.sort(); cells.dedup();
    let mut found=None; 'f:for i in 0..cells.len(){for j in i+1..cells.len(){for k in j+1..cells.len(){ let q=[cells[i],cells[j],cells[k]]; let(x,_)=trial(&b,&q,&mut g,&v,max.min(700000)); if let Res::Spiral(p,_)=x{ if p==p0+2{found=Some(q);break 'f}}}}}
    let Some(q)=found else{println!("run {} (V={}) dir {}: no writer",r,n,dv); continue};
    println!("run {} V={} step {} writer {:?}",r,n,dv,q.iter().map(|c|((c%S) as isize-1024,(c/S) as isize-1024)).collect::<Vec<_>>());
    for spacing in 1..=cap{ let good=Mutex::new(0usize); let ex=Mutex::new(vec![]); let nx=AtomicUsize::new(0);
      std::thread::scope(|sc|for _ in 0..6{sc.spawn(||{let mut g=b.clone(); loop{ let m=nx.fetch_add(1,Relaxed); if m>=1<<bits{break}
        let mut fl=vec![]; for z in 0..bits{ if m>>z&1==1{ for &c in &q{ fl.push((c as isize+dv*(z*spacing) as isize) as usize)}}}
        // a square listed twice is flipped twice
        let mut w=vec![]; g.g.copy_from_slice(&b.g); g.p=b.p; g.h=b.h; for &c in &fl{g.g[c]^=1} let mut dead=false;
        while w.len()<max{ g.go(10000,&mut w); let n=w.len(); if n>5200&&w[n-5200..n-104]==w[n-5096..]{dead=true;break} let(x,y)=(g.p%S,g.p/S); if x<90||x>S-90||y<90||y>S-90{dead=true;break} }
        let mut dec=None; if !dead{ if let(Res::Spiral(p,_),_)=classify(&w,&v){ let mut t=tokens(&w,&v); t.pop(); let n=t.len(); let l=&t[n-p..];
            // read back: number of V between the 88-step words
            let mut gaps=vec![]; let mut on=false; let mut acc=0; for x in l.iter().chain(l.iter()){ if on{acc=x.0; gaps.push(acc); on=false} if x.1.len()==88{on=true} } let _=acc; dec=Some((p,gaps[..gaps.len()/2].to_vec())) } }
        let want=m.count_ones() as usize; let ok=matches!(&dec,Some((p,_)) if *p==p0+2*want); if ok{*good.lock().unwrap()+=1} ex.lock().unwrap().push((m,ok,dec)); }});});
      let mut e=ex.into_inner().unwrap(); e.sort(); println!(" spacing {}V: {}/{} patterns survive with right number of joints",spacing,good.into_inner().unwrap(),1<<bits);
      if spacing==cap{for x in e.iter().take(16){println!("   {:0b$b} {:?}",x.0,(x.1,&x.2),b=bits)}} } }
}
