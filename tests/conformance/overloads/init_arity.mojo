@fieldwise_init
struct W(Copyable, Movable):
    var n: Int
    var m: Int
    def __init__(out self, x: Bool):
        self.n = 7
        self.m = 8

def main():
    var a = W(True)
    var b = W(1, 2)
    print(a.n, a.m, b.n, b.m)
