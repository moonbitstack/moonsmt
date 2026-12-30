///|
/// Return `true` when the regular language accepts the empty string (Brzozowski nullability).
pub fn re_nullable(re : RegLan) -> Bool {
  match re {
    ReNone | ReAllChar | ReRange(_, _) | ReCategory(_) => false
    ReAll | ReStar(_) | ReOpt(_) => true
    ReStr(s) => s.length() == 0
    ReConcat(xs) => {
      for x in xs {
        if !re_nullable(x) {
          return false
        }
      }
      true
    }
    ReUnion(xs) => {
      for x in xs {
        if re_nullable(x) {
          return true
        }
      }
      false
    }
    RePlus(r) => re_nullable(r)
    ReInter(xs) => {
      for x in xs {
        if !re_nullable(x) {
          return false
        }
      }
      true
    }
    ReComp(r) => !re_nullable(r)
  }
}

///|
/// Compute the Brzozowski derivative of `re` with respect to character `c`.
pub fn re_deriv(re : RegLan, c : Char) -> RegLan {
  match re {
    ReNone => ReNone
    ReAllChar => ReStr("")
    ReAll => ReAll
    ReStr(s) => {
      let cs = s.to_array()
      if cs.length() > 0 && cs[0] == c {
        let rest : Array[Char] = []
        for i = 1; i < cs.length(); i = i + 1 {
          rest.push(cs[i])
        }
        ReStr(String::from_array(rest))
      } else {
        ReNone
      }
    }
    ReRange(lo, hi) => if c >= lo && c <= hi { ReStr("") } else { ReNone }
    ReCategory(cat) =>
      if @moonucd.category(c) == cat {
        ReStr("")
      } else {
        ReNone
      }
    ReOpt(r) => re_deriv(r, c)
    ReStar(r) => {
      let dr = re_deriv(r, c)
      if dr is ReNone {
        ReNone
      } else if dr is ReStr("") {
        ReStar(r)
      } else {
        ReConcat([dr, ReStar(r)])
      }
    }
    RePlus(r) => {
      let dr = re_deriv(r, c)
      if dr is ReNone {
        ReNone
      } else if dr is ReStr("") {
        ReStar(r)
      } else {
        ReConcat([dr, ReStar(r)])
      }
    }
    ReUnion(xs) => {
      let ds : Array[RegLan] = []
      for x in xs {
        let dx = re_deriv(x, c)
        if !(dx is ReNone) {
          ds.push(dx)
        }
      }
      if ds.length() == 0 {
        ReNone
      } else if ds.length() == 1 {
        ds[0]
      } else {
        ReUnion(ds)
      }
    }
    ReInter(xs) => {
      let ds : Array[RegLan] = []
      for x in xs {
        let dx = re_deriv(x, c)
        if dx is ReNone {
          return ReNone
        }
        ds.push(dx)
      }
      if ds.length() == 0 {
        ReAll
      } else if ds.length() == 1 {
        ds[0]
      } else {
        ReInter(ds)
      }
    }
    ReComp(r) => ReComp(re_deriv(r, c))
    ReConcat(xs) => {
      if xs.length() == 0 {
        return ReNone
      }
      let head = xs[0]
      let tail : Array[RegLan] = []
      for i = 1; i < xs.length(); i = i + 1 {
        tail.push(xs[i])
      }
      let dhead = re_deriv(head, c)
      let branch1 : RegLan = if dhead is ReNone {
        ReNone
      } else if tail.length() == 0 {
        dhead
      } else if dhead is ReStr("") {
        if tail.length() == 1 {
          tail[0]
        } else {
          ReConcat(tail)
        }
      } else {
        let arr = [dhead]
        for t in tail {
          arr.push(t)
        }
        ReConcat(arr)
      }
      if re_nullable(head) && tail.length() > 0 {
        let rest_re = if tail.length() == 1 { tail[0] } else { ReConcat(tail) }
        let branch2 = re_deriv(rest_re, c)
        match (branch1, branch2) {
          (ReNone, b) => b
          (a, ReNone) => a
          (a, b) => ReUnion([a, b])
        }
      } else {
        branch1
      }
    }
  }
}

///|
/// Match an entire string against a `RegLan` using Brzozowski derivatives (supports `ReInter` and `ReComp`).
pub fn re_matches_deriv(re : RegLan, s : String) -> Bool {
  let mut cur = re
  for c in s {
    cur = re_deriv(cur, c)
    if cur is ReNone {
      return false
    }
  }
  re_nullable(cur)
}

///|
/// Check whether `re` is empty over a bounded sample alphabet via derivative BFS.
pub fn re_is_empty(re : RegLan, alphabet~ : String = "ab01") -> Bool {
  if re_nullable(re) {
    return false
  }
  let queue : Array[RegLan] = [re]
  let mut head = 0
  let mut steps = 0
  while head < queue.length() && steps < 64 {
    let cur = queue[head]
    head = head + 1
    steps = steps + 1
    for c in alphabet {
      let next = re_deriv(cur, c)
      if re_nullable(next) {
        return false
      }
      if !(next is ReNone) && !queue.contains(next) && queue.length() < 64 {
        queue.push(next)
      }
    }
  }
  true
}
