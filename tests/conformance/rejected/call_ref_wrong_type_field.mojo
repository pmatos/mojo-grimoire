struct P(Movable):
    var x: Bool

    def __init__(out self, x: Bool):
        self.x = x

def r(ref a: Int) -> Int:
    return a

def main():
    var p = P(True)
    print(r(p.x))
