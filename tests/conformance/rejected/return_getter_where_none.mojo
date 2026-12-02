struct W(Copyable):
    var a: List[Int]

    def __init__(out self):
        self.a = [1, 2, 3]

    def __getitem__(self, i: Int) -> Int:
        return self.a[i]

def nothing(w: W):
    return w[2]

def main():
    nothing(W())
