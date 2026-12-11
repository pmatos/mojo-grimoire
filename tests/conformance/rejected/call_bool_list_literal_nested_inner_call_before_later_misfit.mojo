@fieldwise_init
struct S(Copyable):
    var n: Bool

def gb(x: List[Bool]) -> Bool:
    return True

def g(x: List[Int]) -> Int:
    return 1

def hb(a: List[Bool], c: Int) -> Int:
    return c

def hi(a: List[Int], c: Int) -> Int:
    return c

def main():
    var s = S(True)
    var b = True
    var l: List[Int] = [1]
    print(hb([gb([[1]])], s))
