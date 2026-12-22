struct A(Movable):
    var a: Int

    def __init__(out self):
        self.a = 2

    def __getitem__(self, s: Slice) -> Int:
        print("get")
        return 1

    def __setitem__(mut self, s: Slice, v: Int):
        print("set", s.start.value(), s.end.value(), v)

def main():
    var a = A()
    a[1:2] = 5
    a[1:2] += 5
    print(a[1:2])
