def f() -> Int:
    return f(0)

struct S:
    var a: Int
    var a: Bool

def f(i: Int) -> Int:
    return i

def f(xs: List[X]) -> Int:
    return 0

struct X:
    var a: Nope

def main():
    pass
