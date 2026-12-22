struct H(Movable):
    var l: List[Int]
    var m: List[Int]

    def __init__(out self):
        self.l = [1]
        self.m = [2]

def main():
    var h = H()
    var a = h.l[0:]
    a = h.m[0:]
    print(a)
