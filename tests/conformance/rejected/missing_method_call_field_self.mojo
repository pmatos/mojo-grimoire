@fieldwise_init
struct S(Movable):
    var x: Int
    def f(self) -> Int:
        return self.x()

def main():
    var s = S(1)
    print(s.f())
