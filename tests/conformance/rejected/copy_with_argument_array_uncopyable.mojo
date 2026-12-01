struct Token(Movable):
    var id: Int

    def __init__(out self, id: Int):
        self.id = id

def main():
    var ts = [Token(1), Token(2)]
    var us = ts.copy(ts)
    print(1)
