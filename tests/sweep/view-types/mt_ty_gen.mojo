def f[E: Copyable & Writable](s: Span[E, _]) -> Int:
    print(s)
    return len(s)

def main():
    var xs: List[Int] = [1, 2]
    print(f(xs[1:]), f([True]))
