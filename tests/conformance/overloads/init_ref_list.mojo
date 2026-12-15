@fieldwise_init
struct W(Copyable, Movable):
    var n: List[Int]
    def __init__(out self, ref x: List[Int]):
        self.n = [88]

def main():
    var xs: List[Int] = [5]
    var a = W(xs)
    var b = W(xs^)
    var c = W([3])
    print(a.n[0], b.n[0], c.n[0])
