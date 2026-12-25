// Independent simulator for a chain of joints on the outgoing wall of the corner 113/193.
// Usage: chain CORNERS "gap,gap,..." [drop=K] [nojoint=K]   each gap: distance from one pair of joints to the next (64 + 8k)
// Everything is painted before lap 0. After that no square is touched except by the ant. Each lap is entered along the clean incoming wall.
use std::{env,fs};
const V:&str="RRRLRLLLLRRRRLRLLLLRLRRRRLLLLRLR";
const J:[&str;2]=["RRRLRLRRLLLLRRLLLLRRLRRRRLRLLLLRLRRRRLLLLRLR","RRRLRLLLLRRRRLRRLRRRRLRLLRLRRRRLRLLLLRRRRLRRRRLRLRLRRRRLRRRRLLLLRLLRRRRLLRLR"];
fn main(){ let a:Vec<String>=env::args().collect(); let t=fs::read_to_string(&a[1]).unwrap(); let c:Vec<String>=t.lines().find(|l|l.starts_with("two113_193 ")).unwrap().split(' ').skip(1).map(|s|s.into()).collect();
 let gaps:Vec<i64>=a[2].split(',').filter(|s|!s.is_empty()).map(|s|s.parse().unwrap()).collect(); let opt=|n:&str|a.iter().find_map(|s|s.strip_prefix(n).map(|z|z.parse::<usize>().unwrap()));
 let(drop,noj)=(opt("drop="),opt("nojoint=")); let mut base=vec![0i64]; for g in &gaps{base.push(base.last().unwrap()+g)}
 let mut js=vec![]; let mut sq=vec![]; for (i,s) in base.iter().enumerate(){ for (k,(b,p)) in [(30,[(19,28),(19,32)]),(68,[(51,64),(54,67)])].iter().enumerate(){ if noj!=Some(2*i+k){js.push(b+s)} if drop!=Some(2*i+k){for q in p{sq.push((q.0+s,q.1+s))}} } }
 let end=*base.last().unwrap(); let laps=end/2+70; let x0=8*laps+100; let y1=8*laps+end+200; let(ox,oy)=(300i64,300i64); let(wx,wy)=(x0+ox+300,y1+oy+300); let mut g=vec![0u8;(wx*wy) as usize]; let mut known=vec![0u8;(wx*wy) as usize]; let at=|x:i64,y:i64|((y+oy)*wx+x+ox) as usize;
 let d=[(0i64,1i64),(1,0),(0,-1),(-1,0)]; let disp=|w:&str|{let(mut x,mut y,mut h)=(0i64,0i64,0usize);for z in w.bytes(){h=(h+if z==b'L'{3}else{1})%4;x+=d[h].0;y+=d[h].1}(x,y,h)};
 let dy=disp(&c[0]).1; assert_eq!(disp(&c[0]),disp(&c[1])); let bit=|v:u8|(v==b'L') as u8;
 // colours before lap 0 = first colour read by the intended laps 0..8
 for m in 0..9i64{ let mut w=V.repeat(((x0-8*m)/4) as usize); assert_eq!((x0-8*m)%4,0); w+=&c[(m%2) as usize]; let mut y=2*m+dy; for b in &js{let q=m%2;let b=b-2*q;assert!(b>=y&&(b-y)%4==0);w+=&V.repeat(((b-y)/4) as usize);w+=J[q as usize];y=b+6} w+=&V.repeat(((y1-6*m-y)/4+4) as usize);
  let(mut x,mut y,mut h)=(x0-6*m,2*m,0usize); for z in w.bytes(){let i=at(x,y);let z=bit(z); if known[i]==0{known[i]=1;g[i]=z}  // g keeps the first colour; flips are tracked in known's upper bits
    let cur=if known[i]&2==0{g[i]}else{1-g[i]}; assert_eq!(cur,z,"intended laps contradict each other"); known[i]^=2; h=(h+if z==1{3}else{1})%4;x+=d[h].0;y+=d[h].1} }
 for q in &sq{let i=at(q.0,q.1);assert!(g[i]==0,"square already black");g[i]=1}
 let v=V.as_bytes(); let mut states=String::new(); let mut last=0;
 for m in 0..laps{ let(mut x,mut y,mut h,mut n)=(x0-6*m,2*m,0usize,0usize); let mut w:Vec<u8>=vec![];
  while y<y1-6*m{ if x< -ox+2||y< -oy+2||x>wx-ox-3||y>wy-oy-3||n>4_000_000{println!("LOST in lap {}",m);println!("{}",states);return} let i=at(x,y); let b=if n<96{bit(v[n%32])}else{g[i]}; g[i]=1-b; w.push(if b==1{b'L'}else{b'R'}); h=(h+if b==1{3}else{1})%4;x+=d[h].0;y+=d[h].1;n+=1 }
  // remove leading walls, then compare with the corner words
  let mut i=0; while w[i..].starts_with(v){i+=32} let ok=c.iter().any(|z|{let z=z.as_bytes(); (0..=i).step_by(32).any(|s|w[s..].starts_with(z)&&w[s+z.len()..].starts_with(v))}); states.push(if ok{'#'}else{'.'});
  // joints left on the outgoing wall: count joint words in the lap
  let s=std::str::from_utf8(&w).unwrap(); let jw=[V.to_string()+J[0]+V,V.to_string()+J[1]+V]; last=js.len()-s.matches(&jw[0]).count()-s.matches(&jw[1]).count(); }
 println!("SURVIVED {} laps, joints {} eaten {}, black squares added {}",laps,js.len(),last,sq.len()); println!("{}",states); }
