def num(n: Int) -> Int:
    print("num", n)
    return n


struct A(Movable):
    var a: Int

    def __init__(out self):
        self.a = 2

    def __getitem__(self, s: Slice) -> Int:
        print("get")
        return s.start.value() + s.end.value()

def mk() -> A:
    print("mk")
    return A()

def main():
    print(mk()[num(1):num(2)], num(3))
