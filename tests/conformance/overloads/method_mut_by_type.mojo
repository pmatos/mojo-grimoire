struct S:
    var v: Int

    def __init__(out self):
        self.v = 0

    def put(mut self, k: Int):
        self.v = k

    def put(mut self, k: Bool):
        self.v = 100


def main():
    var s = S()
    s.put(5)
    print(s.v)
    s.put(True)
    print(s.v)
