struct closure__cut:
    def __init__(out self):
        pass

    def __call__(self, mut a__c: Int, mut b__c: Int):
        a__c += 1
        b__c += 1


def main() raises:
    var x = 1
    var c = closure__cut()
    c(x, x)
    print(x)
