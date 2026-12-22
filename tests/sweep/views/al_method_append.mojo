struct K(Movable):
    var l: List[Int]

    def __init__(out self):
        self.l = [1, 2, 3]

    def v(ref self) -> Span[Int, origin_of(self.l[0])]:
        return self.l[0:]

def main():
    var k = K()
    k.l.extend(k.v())
    print(k.l)
