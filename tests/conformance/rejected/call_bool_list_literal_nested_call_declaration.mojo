def f(var c: List[Int], a: Bool) -> Bool:
    return a

@fieldwise_init
struct S(Copyable):
    var n: Bool

def main():
    var l: List[Int] = [1, 2]
    var y: S = f(l, [1])
