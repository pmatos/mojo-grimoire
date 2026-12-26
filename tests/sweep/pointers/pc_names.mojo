def both(mut a__c: Int, mut b__c: Int):
    a__c += 1
    b__c += 1


def main() raises:
    var x = 1
    both(x, x)
    print(x)
