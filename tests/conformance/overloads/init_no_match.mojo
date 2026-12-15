@fieldwise_init
struct W(Copyable, Movable):
    var n: Int
    var m: Int
    def __init__(out self, x: Bool):
        self.n = 7
        self.m = 8

def main():
    var w = W(1)
    print(w.n, w.m)
