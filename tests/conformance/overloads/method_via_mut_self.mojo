struct S:
    var v: Int

    def __init__(out self):
        self.v = 0

    def bump(mut self):
        self.v += 1

    def bump(mut self, k: Int):
        self.v += k

    def twice(mut self):
        self.bump()
        self.bump(10)


def main():
    var s = S()
    s.twice()
    print(s.v)
