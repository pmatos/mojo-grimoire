struct K(Movable):
    var l: List[Int]

    def __init__(out self):
        self.l = [1, 2, 3]

    def v(ref self) -> Span[Int, origin_of(self.l[0])]:
        return self.l[1:]

    def __deinit__(deinit self):
        print("del K")

def main():
    var k = K()
    var a = k.v()
    print("mid")
    a[0] = 5
    print(a)
    print(K().v())
