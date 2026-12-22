struct K(Movable):
    var l: List[Int]
    var n: Int

    def __init__(out self):
        self.l = [1, 2, 3]
        self.n = 0

    def grow(mut self):
        self.l.append(4)

    def bump(mut self):
        self.n += 1

def main():
    var k = K()
    var a = k.l[0:]
    k.bump()
    print(a)
