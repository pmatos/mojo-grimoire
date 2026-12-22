struct K(Movable):
    var l: List[Int]

    def __init__(out self):
        self.l = [1, 2, 3]

    def m(self):
        var a = self.l[1:]
        a[0] = 5

def main():
    K().m()
