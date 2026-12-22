struct H(Movable):
    var l: List[Int]
    var m: List[Int]

    def __init__(out self):
        self.l = [1, 2]
        self.m = [3, 4]

def pick(ref h: H) -> ref [h] List[Int]:
    return h.l

def main():
    var h = H()
    var a: Bool = pick(h)[0:]
