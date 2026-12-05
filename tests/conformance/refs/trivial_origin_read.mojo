@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int


def get(s: R) -> ref[s] Int:
    return s.x


def main():
    var r = R(1)
    print(get(r))
