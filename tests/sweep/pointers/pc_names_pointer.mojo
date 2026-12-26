def both(mut a__c: Int, b__c: Pointer[mut=True, Int, _]):
    a__c += 1
    b__c[] += 1


def main() raises:
    var x = 1
    both(x, Pointer(to=x))
    print(x)
