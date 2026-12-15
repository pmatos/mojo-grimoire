struct Envelope(TrivialRegisterPassable):
    var payload: Payload

struct Payload(RegisterPassable):
    var n: Int

def main():
    print(1)
