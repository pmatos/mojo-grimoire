@fieldwise_init
struct P(Copyable, RegisterPassable):
    var n: Int

def f() -> Int:
    return 0

struct T:
    var s: Nope

def f(a: P) -> ref [a] P:
    return a

def main():
    pass
