def g(x: List[S]):
    var b: Bool = 5
    print(b)

@fieldwise_init
struct S(Movable):
    var v: Int

    def __init__(out self, v: Int):
        self.v = v

def main():
    print(1)
