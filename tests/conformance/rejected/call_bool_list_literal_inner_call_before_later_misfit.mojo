@fieldwise_init
struct S(Copyable):
    var n: Bool

def f(a: Bool) -> Int:
    return 1

def fl(a: Bool) -> List[Int]:
    return [1]

def h(a: Int, c: Int) -> Int:
    return c

def hl(a: List[Int], c: Int) -> Int:
    return c

def hc(a: Int, var c: List[Int]) -> Int:
    return a

def main():
    var s = S(True)
    var l: List[Int] = [1]
    print(h(f([1]), s))
