@fieldwise_init
struct W(Copyable, Movable):
    var n: Int
    def __init__(out self, ref x: List[Int]):
        self.n = 88

def main():
    var w = W([2])
    print(w.n)
