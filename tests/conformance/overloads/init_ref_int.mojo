@fieldwise_init
struct W(Copyable, Movable):
    var n: Int
    def __init__(out self, ref x: Int):
        self.n = 88

def main():
    var x = 4
    var w = W(x)
    print(w.n)
