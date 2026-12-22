struct K(Movable):
    var l: List[Int]

    def __init__(out self):
        self.l = [1, 2, 3]

    def mm(mut self, a: Span[Int, _]):
        print(len(a))

def main():
    var k = K()
    k.mm(k.l[1:])
