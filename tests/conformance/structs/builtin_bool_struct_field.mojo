@fieldwise_init
struct Bool(Movable):
    var n: Int
def f(a: Bool) -> Int:
    return a.n
def main():
    print(f(Bool(7)))
