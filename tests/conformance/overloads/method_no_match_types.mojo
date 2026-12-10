struct S:
    var v: Int
    def __init__(out self):
        self.v = 0
    def m(self, x: Int, y: Bool) -> Int:
        return 1
    def m(self, x: Bool, y: Int) -> Int:
        return 2
def main():
    var s = S()
    print(s.m(True, True))
