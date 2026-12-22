struct A(Movable):
    var a: Int

    def __init__(out self):
        self.a = 2

    def __getitem__(self, s: Slice, i: Int) -> Int:
        return s.end.value() + i

def main():
    var a = A()
    print(a[1:2, 7])
