@fieldwise_init
struct W(Copyable, Movable):
    var n: List[Int]
    def __init__(out self, mut x: List[Int]):
        self.n = [88]

def main():
    var xs: List[Int] = [6]
    var a = W(xs)
    var b = W(xs.copy())
    print(a.n[0], b.n[0])
