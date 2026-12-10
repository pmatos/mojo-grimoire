@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

struct T:
    var v: Int
    def __init__(out self):
        self.v = 0
    def m(self) -> S:
        return S(1)
    def m(self, out r: S):
        r = S(2)
def main():
    print(1)
