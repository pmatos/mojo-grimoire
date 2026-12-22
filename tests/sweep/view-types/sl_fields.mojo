struct A(Movable):
    var a: Int

    def __init__(out self):
        self.a = 2

    def __getitem__(self, s: Slice) -> Slice:
        return s

def main():
    var a = A()
    print(a[1:2].start.value(), a[1:].end.or_else(9), a[::3].step.value())
    print(a[1:2])
