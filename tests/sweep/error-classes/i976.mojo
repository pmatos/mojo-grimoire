struct S:
    var v: Int
    def __init__(out self, v: Int):
        self.v = v
    def __del__(deinit self) raises:
        print("del")

def main():
    var s = S(1)
    print(s.v)
