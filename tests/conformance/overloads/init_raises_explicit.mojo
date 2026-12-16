@fieldwise_init
struct W(Copyable, Movable):
    var n: Int
    def __init__(out self, flag: Bool) raises:
        self.n = 88

def main():
    var w = W(True)
    print(w.n)
