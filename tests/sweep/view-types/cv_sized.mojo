def f[S: Sized](s: S) -> Int:
    return len(s)

def main():
    var xs: List[Int] = [1, 2]
    print(f(xs[1:]))
