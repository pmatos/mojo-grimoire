struct K(Movable):
    var l: List[Int]

    def __init__(out self):
        self.l = [1, 2, 3]

    def add(mut self, s: Span[Int, _]):
        for x in s:
            self.l.append(x)

def main():
    var k = K()
    var a = k.l[0:]
    k.add(a)
    print(k.l)
