struct S:
    var o: Optional[Int]

    def __init__(out self):
        self.o = None

    def set(mut self, n: Int):
        self.o = n


def main():
    var s = S()
    print(s.o)
    s.set(4)
    print(s.o)
