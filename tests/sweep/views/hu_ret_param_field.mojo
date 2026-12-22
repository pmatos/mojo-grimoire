struct K(Movable):
    var l: List[Int]

    def __init__(out self):
        self.l = [1, 2, 3]

    def v(ref self) -> Span[Int, origin_of(self.l[0])]:
        return self.l[1:]

def main():
    var k = K()
    var a = k.v()
    a[0] = 5
    print(k.v())
    k.l.append(4)
    print(a)
