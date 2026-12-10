struct P(Movable):
    var x: Bool

    def __init__(out self, x: Bool):
        self.x = x

def mu(mut a: Int):
    a += 1

def main():
    var p = P(True)
    mu(p.x)
    print(p.x)
