struct Q(Movable):
    var a: Int

    def __init__(out self):
        self.a = 5

    def __getitem__(ref self, k: Int) -> ref [self] Int:
        print("qget", k)
        return self.a

    def __setitem__(mut self, k: Int, v: Int):
        print("qset", k, v)
        self.a = v


def main():
    var q = Q()
    q[0] = 9
    print(q.a)
